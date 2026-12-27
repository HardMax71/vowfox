# Wrappe bundles the CLI, Z3 and proof modules into a standalone executable.
file(DOWNLOAD https://github.com/Systemcluster/wrappe/releases/download/v1.0.7/wrappe-linux
    "${dist}/wrappe-linux" TLS_VERIFY ON
    EXPECTED_HASH SHA256=2a9e29cc1cfa33e7c3f73f510fae5285880697a1d2fc8f619782abd4f6363e86)
file(DOWNLOAD https://raw.githubusercontent.com/Systemcluster/wrappe/v1.0.7/LICENSE
    "${dist}/wrappe-LICENSE" TLS_VERIFY ON
    EXPECTED_HASH SHA256=d58ac9ac6ec1e81f7028f5dbce0fa252dae0ee540dd970c929b7dfd18d3589c3)
file(CHMOD "${dist}/wrappe-linux" PERMISSIONS OWNER_READ OWNER_EXECUTE)
find_program(z3 z3 REQUIRED)
find_program(strip strip REQUIRED)

set(app "${CMAKE_CURRENT_BINARY_DIR}/vowfox")
set(runtime "${app}/runtime")
set(lib "${runtime}/lib/lean")
file(REMOVE_RECURSE "${app}")
file(MAKE_DIRECTORY "${runtime}/bin" "${lib}" "${app}/licenses")
execute_process(COMMAND "${strip}" -o "${app}/vow" "${build}/bin/vow" COMMAND_ERROR_IS_FATAL ANY)
file(COPY "${z3}" DESTINATION "${runtime}/bin")
foreach(module IN LISTS modules)
    get_filename_component(folder "${module}" DIRECTORY)
    file(MAKE_DIRECTORY "${lib}/${folder}")
    file(COPY_FILE "${build}/lib/lean/${module}" "${lib}/${module}")
endforeach()
file(COPY "${root}/LICENSE" "${root}/lean-toolchain" DESTINATION "${app}")
file(COPY ${licenses} DESTINATION "${app}/licenses")
file(COPY_FILE /usr/share/doc/z3/copyright "${app}/licenses/Z3")
file(COPY_FILE "${dist}/wrappe-LICENSE" "${app}/licenses/Wrappe")

function(pack name)
    execute_process(COMMAND "${dist}/wrappe-linux" --unpack-target local --verification checksum
        --show-information none --compression 12 "${app}" vow "${dist}/${name}"
        COMMAND_ERROR_IS_FATAL ANY)
    file(SHA256 "${dist}/${name}" digest)
    file(WRITE "${dist}/${name}.sha256" "${digest}  ${name}\n")
endfunction()

pack(vow-linux-x86_64)
install(PROGRAMS "${dist}/vow-linux-x86_64" DESTINATION . RENAME vow)
install(FILES "${app}/licenses/Z3" "${app}/licenses/Wrappe" DESTINATION licenses)

option(FULL "Also build the executable that bundles Lean" ON)
if(NOT FULL)
    return()
endif()

# The offline proof runtime needs interpreter data but no headers or static libraries.
file(COPY "${lean}/bin/lean" DESTINATION "${runtime}/bin")
set(std "${lean}/lib/lean")
file(GLOB shared "${std}/libInit_shared.so" "${std}/libleanshared*.so")
file(COPY ${shared} DESTINATION "${lib}")
foreach(package Init Lean Std)
    file(COPY "${std}/${package}" DESTINATION "${lib}" FILES_MATCHING
        PATTERN "*.olean" PATTERN "*.olean.private" PATTERN "*.olean.server" PATTERN "*.ir")
    file(GLOB entry "${std}/${package}.olean*" "${std}/${package}.ir")
    file(COPY ${entry} DESTINATION "${lib}")
endforeach()
pack(vow-linux-x86_64-full)
